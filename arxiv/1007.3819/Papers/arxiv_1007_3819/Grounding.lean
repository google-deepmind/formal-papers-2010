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

public import Papers.arxiv_1007_3819.PropositionalFD
import Mathlib.Data.Fintype.Pi

/-!
# Grounding FO(FD) over Finite Domains (Definition 4.1 and Proposition 4.2)

This module formalizes Section 4.1 of Hou, De Cat, and Denecker (`arXiv:1007.3819`), grounding
function-free FO(FD) theories over finite domains into `PC(FD)` theories and proving exact model
equivalence (Proposition 4.2, `main.tex:332-334`).

## Main definitions

- `GroundAtom`, `toGroundVal`, `ofGroundVal`: bijection between function-free structures on finite
  domain `D` and propositional valuations on `GroundAtom L D`.
- `groundBoundedFormula`, `groundSentence`, `groundRule`, `groundFD`, `groundTheory`:
  Definition 4.1 (`main.tex:314-330`) grounding transformation.

## Main results

- `groundFD_wellFormed`, `groundFD_val_iff`, `groundFD_models_iff`: preservation of well-formedness
  and fixpoint semantics under grounding.
- `models_iff_ground`, `satisfiableOn_iff_ground_satisfiable`: Proposition 4.2 (`main.tex:332-334`).
-/

public section

namespace Papers.arxiv_1007_3819

open FirstOrder Language

/-! ### Grounding FO(FD) over Finite Domains (Definition 4.1 & Proposition 4.2) -/

/-- A ground propositional atom `P(d₁, ..., dₙ)` for a relation symbol `P` of `L` and a tuple of
elements from domain `D`. -/
abbrev GroundAtom (L : Language.{0, 0}) (D : Type) : Type :=
  Σ n : ℕ, L.Relations n × (Fin n → D)

/-- Convert an `L`-structure on `D` to a propositional valuation on `GroundAtom L D`. -/
def toGroundVal {L : Language.{0, 0}} {D : Type} (I : L.Structure D) : GroundAtom L D → Prop :=
  fun ⟨_, R, ds⟩ ↦ I.RelMap R ds

/-- Reconstruct a function-free `L`-structure on `D` from a propositional valuation on
`GroundAtom L D`. -/
@[instance_reducible]
def ofGroundVal {L : Language.{0, 0}} {D : Type} (hfun : ∀ n, IsEmpty (L.Functions n))
    (v : GroundAtom L D → Prop) : L.Structure D where
  funMap {n} f _ := (hfun n).elim f
  RelMap {_} R ds := v ⟨_, R, ds⟩

theorem toGroundVal_ofGroundVal {L : Language.{0, 0}} {D : Type}
    (hfun : ∀ n, IsEmpty (L.Functions n)) (v : GroundAtom L D → Prop) :
    toGroundVal (ofGroundVal hfun v) = v := by
  funext ⟨n, R, ds⟩; rfl

theorem ofGroundVal_toGroundVal {L : Language.{0, 0}} {D : Type}
    (hfun : ∀ n, IsEmpty (L.Functions n)) (I : L.Structure D) :
    ofGroundVal hfun (toGroundVal I) = I := by
  apply structure_ext
  · intro n f _; exact (hfun n).elim f
  · intro n R ds; rfl

/-- Evaluate a term in a function-free language directly from a variable assignment. -/
def evalFFTerm {L : Language.{0, 0}} {α D : Type} (hfun : ∀ n, IsEmpty (L.Functions n))
    (v : α → D) : L.Term α → D
  | .var x => v x
  | .func f _ => (hfun _).elim f

theorem evalFFTerm_eq_realize {L : Language.{0, 0}} {α D : Type}
    (hfun : ∀ n, IsEmpty (L.Functions n)) (I : L.Structure D) (v : α → D) (t : L.Term α) :
    evalFFTerm hfun v t = @Term.realize L D I α v t := by
  cases t with
  | var x => rfl
  | func f _ => exact (hfun _).elim f

/-- Definition 4.1 (`main.tex:314-330`): grounding of a bounded FO formula over a finite domain `D`
under variable assignments `v : Fin ar → D` and `xs : Fin m → D`. -/
noncomputable def groundBoundedFormula {L : Language.{0, 0}} {D : Type}
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    {ar : ℕ} : ∀ {m : ℕ}, L.BoundedFormula (Fin ar) m → (Fin ar → D) → (Fin m → D) →
      PropFormula (GroundAtom L D)
  | _, .falsum, _, _ => .bot
  | _, .equal t₁ t₂, v, xs =>
    if evalFFTerm hfun (Sum.elim v xs) t₁ = evalFFTerm hfun (Sum.elim v xs) t₂ then .top else .bot
  | _, .rel R ts, v, xs =>
    .atom ⟨_, R, fun i ↦ evalFFTerm hfun (Sum.elim v xs) (ts i)⟩
  | _, .imp φ₁ φ₂, v, xs =>
    .imp (groundBoundedFormula hfun φ₁ v xs) (groundBoundedFormula hfun φ₂ v xs)
  | _, .all φ₁, v, xs =>
    PropFormula.bigAnd ((Finset.univ : Finset D).toList.map fun d ↦
      groundBoundedFormula hfun φ₁ v (Fin.snoc (α := fun _ ↦ D) xs d))

/-- Grounding of an FO sentence over a finite domain `D`. -/
noncomputable def groundSentence {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (φ : L.Sentence) : PropFormula (GroundAtom L D) :=
  groundBoundedFormula hfun (φ.relabel Empty.elim) Fin.elim0 Fin.elim0

theorem groundBoundedFormula_eval {L : Language.{0, 0}} {D : Type}
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (I : L.Structure D) {ar m : ℕ} (φ : L.BoundedFormula (Fin ar) m) :
    ∀ (v : Fin ar → D) (xs : Fin m → D),
      (groundBoundedFormula hfun φ v xs).eval (toGroundVal I) ↔
        @BoundedFormula.Realize L D I (Fin ar) m φ v xs := by
  induction φ with
  | falsum => intro v xs; simp [groundBoundedFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro v xs
    simp only [groundBoundedFormula, BoundedFormula.Realize, ← evalFFTerm_eq_realize hfun I]
    by_cases h : evalFFTerm hfun (Sum.elim v xs) t₁ = evalFFTerm hfun (Sum.elim v xs) t₂ <;>
      simp [h]
  | rel R ts =>
    intro v xs
    simp only [groundBoundedFormula, PropFormula.eval_atom, toGroundVal, BoundedFormula.Realize]
    exact iff_of_eq (congrArg (I.RelMap R) (funext fun i ↦ evalFFTerm_eq_realize hfun I _ (ts i)))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro v xs
    simp [groundBoundedFormula, BoundedFormula.Realize, ih₁ v xs, ih₂ v xs]
  | all φ₁ ih =>
    intro v xs
    simp only [groundBoundedFormula, PropFormula.eval_bigAnd, List.mem_map, Finset.mem_toList,
      Finset.mem_univ, true_and, BoundedFormula.Realize]
    constructor
    · intro h d; exact (ih v (Fin.snoc (α := fun _ ↦ D) xs d)).mp (h _ ⟨d, rfl⟩)
    · rintro h _ ⟨d, rfl⟩; exact (ih v (Fin.snoc (α := fun _ ↦ D) xs d)).mpr (h d)

theorem groundSentence_eval {L : Language.{0, 0}} {D : Type}
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (I : L.Structure D) (φ : L.Sentence) :
    (groundSentence D hfun φ).eval (toGroundVal I) ↔ @Sentence.Realize L D I φ := by
  rw [groundSentence, groundBoundedFormula_eval]
  let _ : L.Structure D := I
  have h1 : @Formula.Realize L D I (Fin 0) (φ.relabel (Empty.elim : Empty → Fin 0)) Fin.elim0 ↔
      @Formula.Realize L D I Empty φ default := by
    have hfn : ((Fin.elim0 : Fin 0 → D) ∘ (Empty.elim : Empty → Fin 0)) = default :=
      Subsingleton.elim _ _
    rw [Formula.realize_relabel, hfn]
  exact h1

theorem groundBoundedFormula_occursWithPol {L : Language.{0, 0}} {D : Type}
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    {ar m : ℕ} (φ : L.BoundedFormula (Fin ar) m) :
    ∀ (v : Fin ar → D) (xs : Fin m → D) (pol : Bool) (a : GroundAtom L D),
      PropFormula.OccursWithPol (groundBoundedFormula hfun φ v xs) pol a →
        OccursWithPol φ pol ⟨a.1, a.2.1⟩ := by
  induction φ with
  | falsum => intro _ _ _ _; simp [groundBoundedFormula]
  | equal t₁ t₂ =>
    intro v xs pol a
    simp only [groundBoundedFormula]
    split_ifs <;> simp
  | rel R ts =>
    intro v xs pol a
    simp only [groundBoundedFormula, PropFormula.occursWithPol_atom, occursWithPol_rel]
    rintro ⟨rfl, hEq⟩
    refine ⟨rfl, ?_⟩
    cases a; cases hEq; rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro v xs pol a
    simp only [groundBoundedFormula, PropFormula.occursWithPol_imp, occursWithPol_imp]
    rintro (h1 | h2)
    · exact Or.inl (ih₁ v xs (!pol) a h1)
    · exact Or.inr (ih₂ v xs pol a h2)
  | all φ₁ ih =>
    intro v xs pol a
    simp only [groundBoundedFormula, PropFormula.occursWithPol_bigAnd, List.mem_map,
      occursWithPol_all]
    rintro ⟨_, ⟨d, _, rfl⟩, h⟩
    exact ih v (Fin.snoc (α := fun _ ↦ D) xs d) pol a h

/-- Grounding of a single FO rule `r` over finite domain `D`: one propositional rule per tuple
`ds : Fin r.arity → D`. -/
noncomputable def groundRule {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (r : Rule L) : List (PropRule (GroundAtom L D)) :=
  (Finset.univ : Finset (Fin r.arity → D)).toList.map fun ds ↦
    ⟨⟨r.arity, r.head, ds⟩, groundBoundedFormula hfun r.body ds Fin.elim0⟩

/-- Definition 4.1 (`main.tex:314-330`): grounding of an FO fixpoint definition `Δ` over finite
domain `D`. -/
noncomputable def groundFD {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n)) :
    FixpointDef L → PropFD (GroundAtom L D)
  | .mk k rs ds =>
    .mk k ((rs.map (groundRule D hfun)).flatten) (ds.map (groundFD D hfun))

/-- Definition 4.1 (`main.tex:314-330`): grounding `G(T)` of a function-free FO(FD) theory `T`
over finite domain `D`. -/
noncomputable def groundTheory {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (T : FOFDTheory L) : PCFDTheory (GroundAtom L D) where
  formulas := (groundSentence D hfun) '' T.sentences
  defs := (groundFD D hfun) '' T.defs

theorem groundTheory_formulas {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (T : FOFDTheory L) :
    (groundTheory D hfun T).formulas = (groundSentence D hfun) '' T.sentences := by rfl

theorem groundTheory_defs {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (T : FOFDTheory L) :
    (groundTheory D hfun T).defs = (groundFD D hfun) '' T.defs := by rfl

theorem groundFD_localAtoms {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (Δ : FixpointDef L) (a : GroundAtom L D) :
    a ∈ (groundFD D hfun Δ).localAtoms ↔ (⟨a.1, a.2.1⟩ : RelSym L) ∈ Δ.localPreds := by
  cases Δ with
  | mk k rs ds =>
    rw [groundFD, PropFD.mem_localAtoms_mk, FixpointDef.mem_localPreds_iff]
    simp only [FixpointDef.rules_mk, List.mem_flatten, List.mem_map, groundRule]
    constructor
    · rintro ⟨pr, ⟨_, ⟨r, hr, rfl⟩, hmem⟩, rfl⟩
      rcases List.mem_map.mp hmem with ⟨ds', _, rfl⟩
      exact ⟨r, hr, rfl⟩
    · rintro ⟨r, hr, hsym⟩
      rcases a with ⟨n, R, ds'⟩
      rcases r with ⟨ar, hd, bd⟩
      rw [Rule.headSym_mk] at hsym
      cases hsym
      refine ⟨⟨⟨n, R, ds'⟩, groundBoundedFormula hfun bd ds' Fin.elim0⟩,
        ⟨_, ⟨⟨n, R, bd⟩, hr, rfl⟩, ?_⟩, rfl⟩
      exact List.mem_map.mpr ⟨ds', Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩

theorem groundFD_definedAtoms {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (Δ : FixpointDef L) (a : GroundAtom L D) :
    a ∈ (groundFD D hfun Δ).definedAtoms ↔ (⟨a.1, a.2.1⟩ : RelSym L) ∈ Δ.definedPreds := by
  induction Δ using FixpointDef.ind with
  | hmk k rs ds ih =>
    rw [groundFD, PropFD.mem_definedAtoms_mk, FixpointDef.mem_definedPreds_mk]
    constructor
    · rintro (h1 | ⟨d', hd', ha⟩)
      · have hloc : a ∈ (groundFD D hfun (.mk k rs ds)).localAtoms := by
          rw [groundFD]; exact (PropFD.mem_localAtoms_mk k _ _ a).mpr h1
        exact Or.inl ((FixpointDef.mem_localPreds_iff ..).mp
          ((groundFD_localAtoms D hfun (.mk k rs ds) a).mp hloc))
      · rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
        exact Or.inr ⟨d, hd, (ih d hd).mp ha⟩
    · rintro (h1 | ⟨d, hd, ha⟩)
      · have hloc : a ∈ (groundFD D hfun (.mk k rs ds)).localAtoms :=
          (groundFD_localAtoms D hfun (.mk k rs ds) a).mpr
            ((FixpointDef.mem_localPreds_iff ..).mpr h1)
        rw [groundFD] at hloc
        exact Or.inl ((PropFD.mem_localAtoms_mk k _ _ a).mp hloc)
      · exact Or.inr ⟨groundFD D hfun d, List.mem_map.mpr ⟨d, hd, rfl⟩, (ih d hd).mpr ha⟩

theorem groundFD_occursWithPol {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (Δ : FixpointDef L) (pol : Bool) (a : GroundAtom L D) :
    PropFD.OccursWithPol (groundFD D hfun Δ) pol a →
      FixpointDef.occursWithPol Δ pol ⟨a.1, a.2.1⟩ := by
  induction Δ using FixpointDef.ind with
  | hmk k rs ds ih =>
    rw [groundFD, PropFD.occursWithPol_mk, FixpointDef.occursWithPol_mk]
    rintro (⟨pr, hpr, hocc⟩ | ⟨d', hd', hocc⟩)
    · simp only [List.mem_flatten, List.mem_map, groundRule] at hpr
      rcases hpr with ⟨_, ⟨r, hr, rfl⟩, hmem⟩
      rcases List.mem_map.mp hmem with ⟨ds', _, rfl⟩
      exact Or.inl ⟨r, hr, groundBoundedFormula_occursWithPol hfun r.body ds' Fin.elim0 pol a hocc⟩
    · rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      exact Or.inr ⟨d, hd, ih d hd hocc⟩

theorem groundFD_occursAtom {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (Δ : FixpointDef L) (a : GroundAtom L D) :
    PropFD.OccursAtom (groundFD D hfun Δ) a →
      FixpointDef.occursPred Δ ⟨a.1, a.2.1⟩ := by
  induction Δ using FixpointDef.ind with
  | hmk k rs ds ih =>
    rw [groundFD, PropFD.occursAtom_mk, FixpointDef.occursPred_mk]
    rintro (⟨pr, hpr, rfl | hocc⟩ | ⟨d', hd', hocc⟩)
    · simp only [List.mem_flatten, List.mem_map, groundRule] at hpr
      rcases hpr with ⟨_, ⟨r, hr, rfl⟩, hmem⟩
      rcases List.mem_map.mp hmem with ⟨ds', _, rfl⟩
      exact Or.inl ⟨r, hr, Or.inl rfl⟩
    · simp only [List.mem_flatten, List.mem_map, groundRule] at hpr
      rcases hpr with ⟨_, ⟨r, hr, rfl⟩, hmem⟩
      rcases List.mem_map.mp hmem with ⟨ds', _, rfl⟩
      refine Or.inl ⟨r, hr, Or.inr ((occursRel_iff ..).mpr ?_)⟩
      rw [PropFormula.occurs_iff] at hocc
      rcases hocc with h1 | h2
      · exact Or.inl (groundBoundedFormula_occursWithPol hfun r.body ds' Fin.elim0 true a h1)
      · exact Or.inr (groundBoundedFormula_occursWithPol hfun r.body ds' Fin.elim0 false a h2)
    · rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      exact Or.inr ⟨d, hd, ih d hd hocc⟩

theorem groundFD_wellFormed {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (Δ : FixpointDef L) (hWF : Δ.WellFormed) :
    (groundFD D hfun Δ).WellFormed := by
  induction Δ using FixpointDef.ind with
  | hmk k rs ds ih =>
    rcases (FixpointDef.wellFormed_mk k rs ds).mp hWF with ⟨hdsWF, hPos, hLocDisj, hPw, hOpenSub⟩
    rw [groundFD, PropFD.wellFormed_mk]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro d' hd'
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      exact ih d hd (hdsWF d hd)
    · intro a ha hocc
      rw [← groundFD] at ha hocc
      exact hPos ⟨a.1, a.2.1⟩ ((groundFD_definedAtoms D hfun (.mk k rs ds) a).mp ha)
        (groundFD_occursWithPol D hfun (.mk k rs ds) false a hocc)
    · intro d' hd'
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      rw [Set.disjoint_left]
      intro a hal had
      rw [← groundFD] at hal
      exact Set.disjoint_left.mp (hLocDisj d hd)
        ((groundFD_localAtoms D hfun (.mk k rs ds) a).mp hal)
        ((groundFD_definedAtoms D hfun d a).mp had)
    · rw [List.pairwise_map]
      refine hPw.imp (fun {d₁ d₂} hdisj ↦ ?_)
      rw [Set.disjoint_left]
      intro a h1 h2
      exact Set.disjoint_left.mp hdisj
        ((groundFD_definedAtoms D hfun d₁ a).mp h1)
        ((groundFD_definedAtoms D hfun d₂ a).mp h2)
    · intro d' hd' a ha
      rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
      rw [PropFD.mem_openAtoms_iff] at ha
      rcases ha with ⟨hocc, hnotdef⟩
      have hop : (⟨a.1, a.2.1⟩ : RelSym L) ∈ d.openPreds :=
        (FixpointDef.mem_openPreds_iff d _).mpr
          ⟨groundFD_occursAtom D hfun d a hocc,
           fun hdef ↦ hnotdef ((groundFD_definedAtoms D hfun d a).mpr hdef)⟩
      rcases hOpenSub d hd hop with hopP | hlocP
      · left
        have hopP' := (FixpointDef.mem_openPreds_iff (.mk k rs ds) _).mp hopP
        rw [PropFD.mem_openAtoms_iff]
        exact ⟨(PropFD.occursAtom_mk ..).mpr
            (Or.inr ⟨groundFD D hfun d, List.mem_map.mpr ⟨d, hd, rfl⟩, hocc⟩),
          fun hdef ↦ by
            rw [← groundFD] at hdef
            exact hopP'.2 ((groundFD_definedAtoms D hfun (.mk k rs ds) a).mp hdef)⟩
      · right
        rw [← groundFD]
        exact (groundFD_localAtoms D hfun (.mk k rs ds) a).mpr hlocP

/-- Order isomorphism between FO relation assignments on `Δ.definedPreds` and propositional sets on
`(groundFD D hfun Δ).definedAtoms`. -/
private def assignEquivGround {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (Δ : FixpointDef L) :
    RelAssignment L D Δ.definedPreds ≃o Set (groundFD D hfun Δ).definedAtoms where
  toFun X := { a | X ⟨⟨a.1.1, a.1.2.1⟩, (groundFD_definedAtoms D hfun Δ a.1).mp a.2⟩ a.1.2.2 }
  invFun S p xs :=
    ⟨⟨p.1.1, p.1.2, xs⟩, (groundFD_definedAtoms D hfun Δ ⟨p.1.1, p.1.2, xs⟩).mpr p.2⟩ ∈ S
  left_inv X := by funext ⟨⟨n, R⟩, hp⟩ xs; rfl
  right_inv S := by apply Set.ext; rintro ⟨⟨n, R, ds⟩, ha⟩; rfl
  map_rel_iff' := by
    intro X Y
    constructor
    · intro h ⟨⟨n, R⟩, hp⟩ xs hx
      exact h (a := ⟨⟨n, R, xs⟩, (groundFD_definedAtoms D hfun Δ ⟨n, R, xs⟩).mpr hp⟩) hx
    · intro h ⟨⟨n, R, ds⟩, ha⟩ hx
      exact h ⟨⟨n, R⟩, (groundFD_definedAtoms D hfun Δ ⟨n, R, ds⟩).mp ha⟩ ds hx

theorem groundFD_val_iff {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (Δ : FixpointDef L) (hWF : Δ.WellFormed) (I : L.Structure D)
    (a : (groundFD D hfun Δ).definedAtoms) :
    a ∈ PropFD.val (groundFD D hfun Δ) (toGroundVal I) ↔
      FixpointDef.fdVal Δ I
        ⟨⟨a.1.1, a.1.2.1⟩, (groundFD_definedAtoms D hfun Δ a.1).mp a.2⟩ a.1.2.2 := by
  have hmain : ∀ (Δ : FixpointDef L), Δ.WellFormed → ∀ (I : L.Structure D),
      PropFD.val (groundFD D hfun Δ) (toGroundVal I) =
        assignEquivGround D hfun Δ (FixpointDef.fdVal Δ I) := by
    intro Δ' hWF'
    induction Δ' using FixpointDef.ind with
    | hmk k rs ds ih =>
      intro I
      have hWFg := groundFD_wellFormed D hfun (.mk k rs ds) hWF'
      have hWF'' := (FixpointDef.wellFormed_mk k rs ds).mp hWF'
      have hWFg' := (PropFD.wellFormed_mk k ((rs.map (groundRule D hfun)).flatten)
        (ds.map (groundFD D hfun))).mp (by simpa only [groundFD] using hWFg)
      have hGd : groundFD D hfun (.mk k rs ds) =
          .mk k ((rs.map (groundRule D hfun)).flatten) (ds.map (groundFD D hfun)) := by
        rw [groundFD]
      have hOpLocG : ∀ (X : Set (groundFD D hfun (.mk k rs ds)).definedAtoms)
          (b : (groundFD D hfun (.mk k rs ds)).definedAtoms),
          b.1 ∈ (groundFD D hfun (.mk k rs ds)).localAtoms →
          (b ∈ PropFD.opFun (groundFD D hfun (.mk k rs ds)) (toGroundVal I) X ↔
            PropFD.evalRuleList ((rs.map (groundRule D hfun)).flatten)
              (PropFD.overrideVal
                (PropFD.applySubdefsVal (ds.map (groundFD D hfun)) (toGroundVal I)
                  (PropFD.overrideVal (toGroundVal I)
                    (PropFD.restrictSet
                      (PropFD.localAtoms_subset_definedAtoms (groundFD D hfun (.mk k rs ds))) X)))
                (PropFD.restrictSet
                  (PropFD.localAtoms_subset_definedAtoms (groundFD D hfun (.mk k rs ds))) X))
              b.1) := by
        have hgen : ∀ (Dg : PropFD (GroundAtom L D))
            (heq : Dg = .mk k ((rs.map (groundRule D hfun)).flatten) (ds.map (groundFD D hfun)))
            (X : Set Dg.definedAtoms) (b : Dg.definedAtoms) (hb : b.1 ∈ Dg.localAtoms),
            b ∈ PropFD.opFun Dg (toGroundVal I) X ↔
              PropFD.evalRuleList ((rs.map (groundRule D hfun)).flatten)
                (PropFD.overrideVal
                  (PropFD.applySubdefsVal (ds.map (groundFD D hfun)) (toGroundVal I)
                    (PropFD.overrideVal (toGroundVal I)
                      (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms Dg) X)))
                  (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms Dg) X))
                b.1 := by
          rintro _ rfl X b hb; exact PropFD.opFun_local (toGroundVal I) X b hb
        exact hgen _ hGd
      have hOpSubG : ∀ (X : Set (groundFD D hfun (.mk k rs ds)).definedAtoms)
          {d : FixpointDef L} (hd : d ∈ ds) (b : (groundFD D hfun d).definedAtoms)
          (hbAll : b.1 ∈ (groundFD D hfun (.mk k rs ds)).definedAtoms),
          (⟨b.1, hbAll⟩ : (groundFD D hfun (.mk k rs ds)).definedAtoms) ∈
              PropFD.opFun (groundFD D hfun (.mk k rs ds)) (toGroundVal I) X ↔
            b ∈ PropFD.val (groundFD D hfun d)
              (PropFD.overrideVal (toGroundVal I)
                (PropFD.restrictSet
                  (PropFD.localAtoms_subset_definedAtoms (groundFD D hfun (.mk k rs ds))) X)) := by
        have hgen : ∀ (Dg : PropFD (GroundAtom L D))
            (heq : Dg = .mk k ((rs.map (groundRule D hfun)).flatten) (ds.map (groundFD D hfun)))
            (hWFD : Dg.WellFormed) (X : Set Dg.definedAtoms)
            {d : FixpointDef L} (hd : d ∈ ds) (b : (groundFD D hfun d).definedAtoms)
            (hbAll : b.1 ∈ Dg.definedAtoms),
            (⟨b.1, hbAll⟩ : Dg.definedAtoms) ∈ PropFD.opFun Dg (toGroundVal I) X ↔
              b ∈ PropFD.val (groundFD D hfun d)
                (PropFD.overrideVal (toGroundVal I)
                  (PropFD.restrictSet (PropFD.localAtoms_subset_definedAtoms Dg) X)) := by
          rintro _ rfl hWFD X d hd b hbAll
          exact PropFD.opFun_subdef hWFD (toGroundVal I) X (List.mem_map.mpr ⟨d, hd, rfl⟩) b
        exact hgen _ hGd hWFg
      let e := assignEquivGround D hfun (.mk k rs ds)
      have hop : ∀ X : RelAssignment L D (FixpointDef.mk k rs ds).definedPreds,
          PropFD.op (groundFD D hfun (.mk k rs ds)) hWFg (toGroundVal I) (e X) =
            e (FixpointDef.fdOp (.mk k rs ds) hWF' I X) := by
        intro X
        apply Set.ext
        rintro ⟨⟨n, R, ds'⟩, ha⟩
        rw [PropFD.op_apply]
        change _ ↔ FixpointDef.fdOp (.mk k rs ds) hWF' I X
          ⟨⟨n, R⟩, (groundFD_definedAtoms D hfun (.mk k rs ds) ⟨n, R, ds'⟩).mp ha⟩ ds'
        rw [FixpointDef.fdOp_apply]
        let XlocFO := restrictAssign (FixpointDef.localPreds_subset_definedPreds (.mk k rs ds)) X
        let XlocP := PropFD.restrictSet
          (PropFD.localAtoms_subset_definedAtoms (groundFD D hfun (.mk k rs ds))) (e X)
        have hIlocEq : toGroundVal (overrideStructure I XlocFO) =
            PropFD.overrideVal (toGroundVal I) XlocP := by
          funext ⟨m, Q, qs⟩
          apply propext
          by_cases hloc : (⟨m, Q⟩ : RelSym L) ∈ (FixpointDef.mk k rs ds).localPreds
          · have hlocP : (⟨m, Q, qs⟩ : GroundAtom L D) ∈
                (groundFD D hfun (.mk k rs ds)).localAtoms :=
              (groundFD_localAtoms D hfun (.mk k rs ds) _).mpr hloc
            rw [toGroundVal, overrideStructure_relMap_of_mem I XlocFO hloc qs,
              PropFD.overrideVal_of_mem _ _ hlocP]
            dsimp only [XlocFO, XlocP]
            rw [PropFD.mem_restrictSet]; rfl
          · have hlocP : (⟨m, Q, qs⟩ : GroundAtom L D) ∉
                (groundFD D hfun (.mk k rs ds)).localAtoms :=
              fun h ↦ hloc ((groundFD_localAtoms D hfun (.mk k rs ds) _).mp h)
            rw [toGroundVal, overrideStructure_relMap_of_not_mem I XlocFO hloc qs,
              PropFD.overrideVal_of_not_mem _ _ hlocP]
            rfl
        by_cases hloc : (⟨n, R⟩ : RelSym L) ∈ (FixpointDef.mk k rs ds).localPreds
        · have hlocP : (⟨n, R, ds'⟩ : GroundAtom L D) ∈
              (groundFD D hfun (.mk k rs ds)).localAtoms :=
            (groundFD_localAtoms D hfun (.mk k rs ds) _).mpr hloc
          rw [hOpLocG (e X) ⟨⟨n, R, ds'⟩, ha⟩ hlocP,
            FixpointDef.fdOpFun_local I X ⟨⟨n, R⟩, _⟩ hloc ds', FixpointDef.evalRuleList_iff]
          let IstepFO := withRelValuation I
            (overrideRelValuation
              (FixpointDef.applySubdefsVal ds (toRelValuation I) (overrideStructure I XlocFO))
              XlocFO)
          let IstepP := PropFD.overrideVal
            (PropFD.applySubdefsVal (ds.map (groundFD D hfun)) (toGroundVal I)
              (PropFD.overrideVal (toGroundVal I) XlocP))
            XlocP
          have hStepEq : toGroundVal IstepFO = IstepP := by
            funext ⟨m, Q, qs⟩
            apply propext
            by_cases hmL : (⟨m, Q⟩ : RelSym L) ∈ (FixpointDef.mk k rs ds).localPreds
            · have hmLP : (⟨m, Q, qs⟩ : GroundAtom L D) ∈
                  (groundFD D hfun (.mk k rs ds)).localAtoms :=
                (groundFD_localAtoms D hfun (.mk k rs ds) _).mpr hmL
              dsimp only [IstepP]
              rw [toGroundVal, withRelValuation_relMap, overrideRelValuation_of_mem _ _ hmL,
                PropFD.overrideVal_of_mem _ _ hmLP]
              dsimp only [XlocFO, XlocP]; rw [PropFD.mem_restrictSet]; rfl
            · have hmLP : (⟨m, Q, qs⟩ : GroundAtom L D) ∉
                  (groundFD D hfun (.mk k rs ds)).localAtoms :=
                fun h ↦ hmL ((groundFD_localAtoms D hfun (.mk k rs ds) _).mp h)
              dsimp only [IstepP]
              rw [toGroundVal, withRelValuation_relMap, overrideRelValuation_of_not_mem _ _ hmL,
                PropFD.overrideVal_of_not_mem _ _ hmLP]
              by_cases hmSub : ∃ d ∈ ds, (⟨m, Q⟩ : RelSym L) ∈ d.definedPreds
              · rcases hmSub with ⟨d, hd, hmd⟩
                have hmdP : (⟨m, Q, qs⟩ : GroundAtom L D) ∈ (groundFD D hfun d).definedAtoms :=
                  (groundFD_definedAtoms D hfun d _).mpr hmd
                rw [FixpointDef.applySubdefsVal_of_mem hWF''.2.2.2.1 _ _ hd hmd qs,
                  PropFD.applySubdefsVal_of_mem hWFg'.2.2.2.1 _ _
                    (List.mem_map.mpr ⟨d, hd, rfl⟩) hmdP,
                  ← hIlocEq, ih d hd (hWF''.1 d hd)]
                rfl
              · push Not at hmSub
                have hmSubP : ∀ d' ∈ ds.map (groundFD D hfun),
                    (⟨m, Q, qs⟩ : GroundAtom L D) ∉ d'.definedAtoms := by
                  intro d' hd' hm'
                  rcases List.mem_map.mp hd' with ⟨d, hd, rfl⟩
                  exact hmSub d hd ((groundFD_definedAtoms D hfun d _).mp hm')
                rw [FixpointDef.applySubdefsVal_of_not_mem ds _ _ hmSub qs,
                  PropFD.applySubdefsVal_of_not_mem _ _ _ hmSubP]
                rfl
          rw [PropFD.evalRuleList_iff]
          simp only [List.mem_flatten, List.mem_map, groundRule]
          constructor
          · rintro ⟨_, ⟨_, ⟨r, hr, rfl⟩, hmem⟩, hhead, hbody⟩
            rcases List.mem_map.mp hmem with ⟨ds₀, _, rfl⟩
            rcases r with ⟨ar, hd, bd⟩
            dsimp only at hhead hbody
            cases hhead
            refine ⟨⟨n, R, bd⟩, hr, rfl, rfl, ?_⟩
            change PropFormula.eval IstepP _ at hbody
            rw [← hStepEq, groundBoundedFormula_eval] at hbody
            exact hbody
          · rintro ⟨⟨ar, hd, bd⟩, hr, hlen, hhead, hbody⟩
            dsimp only at hlen hhead hbody
            subst hlen
            dsimp only at hhead
            subst hhead
            refine ⟨⟨⟨ar, hd, ds'⟩, groundBoundedFormula hfun bd ds' Fin.elim0⟩,
              ⟨_, ⟨⟨ar, hd, bd⟩, hr, rfl⟩,
                List.mem_map.mpr ⟨ds', Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩, rfl, ?_⟩
            change PropFormula.eval IstepP _
            rw [← hStepEq, groundBoundedFormula_eval]
            exact hbody
        · rcases (FixpointDef.mem_definedPreds_mk k rs ds ⟨n, R⟩).mp
              ((groundFD_definedAtoms D hfun (.mk k rs ds) ⟨n, R, ds'⟩).mp ha) with
              h1 | ⟨d, hd, hnd⟩
          · exact False.elim (hloc ((FixpointDef.mem_localPreds_iff ..).mpr h1))
          · have hndP : (⟨n, R, ds'⟩ : GroundAtom L D) ∈ (groundFD D hfun d).definedAtoms :=
              (groundFD_definedAtoms D hfun d _).mpr hnd
            have h1 := hOpSubG (e X) hd ⟨⟨n, R, ds'⟩, hndP⟩ ha
            have h2 := FixpointDef.fdOpFun_subdef hWF' I X hd ⟨⟨n, R⟩, hnd⟩ ds'
            rw [h1, ← hIlocEq, ih d hd (hWF''.1 d hd)]
            exact (iff_of_eq h2).symm
      cases k with
      | lfp =>
        rw [PropFD.val_eq_lfp _ hWFg (toGroundVal I) (by rw [groundFD, PropFD.kind_mk]),
          FixpointDef.fdVal_eq_lfp _ hWF' I rfl]
        apply le_antisymm
        · apply OrderHom.lfp_le
          rw [hop, (FixpointDef.fdOp (.mk .lfp rs ds) hWF' I).map_lfp]
        · change e _ ≤ _
          rw [← e.le_symm_apply]
          apply OrderHom.lfp_le
          rw [e.le_symm_apply, ← hop, e.apply_symm_apply,
            (PropFD.op (groundFD D hfun (.mk .lfp rs ds)) hWFg (toGroundVal I)).map_lfp]
      | gfp =>
        rw [PropFD.val_eq_gfp _ hWFg (toGroundVal I) (by rw [groundFD, PropFD.kind_mk]),
          FixpointDef.fdVal_eq_gfp _ hWF' I rfl]
        apply le_antisymm
        · change _ ≤ e _
          rw [← e.symm_apply_le]
          apply OrderHom.le_gfp
          rw [e.symm_apply_le, ← hop, e.apply_symm_apply,
            (PropFD.op (groundFD D hfun (.mk .gfp rs ds)) hWFg (toGroundVal I)).map_gfp]
        · apply OrderHom.le_gfp
          rw [hop, (FixpointDef.fdOp (.mk .gfp rs ds) hWF' I).map_gfp]
  exact Set.ext_iff.mp (hmain Δ hWF I) a

theorem groundFD_models_iff {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (Δ : FixpointDef L) (hWF : Δ.WellFormed) (I : L.Structure D) :
    Δ.Models I ↔ (groundFD D hfun Δ).Models (toGroundVal I) := by
  rw [FixpointDef.models_iff, PropFD.models_iff]
  constructor
  · intro hM ⟨⟨n, R, ds⟩, ha⟩
    rw [groundFD_val_iff D hfun Δ hWF I ⟨⟨n, R, ds⟩, ha⟩]
    exact iff_of_eq (congrFun (congrFun hM ⟨⟨n, R⟩, (groundFD_definedAtoms D hfun Δ _).mp ha⟩) ds)
  · intro hM
    funext ⟨⟨n, R⟩, hp⟩ ds
    have h1 := hM ⟨⟨n, R, ds⟩, (groundFD_definedAtoms D hfun Δ _).mpr hp⟩
    rw [groundFD_val_iff D hfun Δ hWF I] at h1
    exact propext h1

/-- Proposition 4.2 (`main.tex:332-334`): over any finite domain `D`, an interpretation `I` models
a function-free FO(FD) theory `T` (with well-formed definitions) iff its propositional valuation
`toGroundVal I` models the grounding `groundTheory D hfun T`. -/
theorem models_iff_ground {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (T : FOFDTheory L) (hWF : ∀ Δ ∈ T.defs, Δ.WellFormed) (I : L.Structure D) :
    T.Models I ↔ (groundTheory D hfun T).Models (toGroundVal I) := by
  rw [FOFDTheory.models_iff, PCFDTheory.models_iff]
  constructor
  · rintro ⟨hS, hD⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨φ, hφ, rfl⟩; exact (groundSentence_eval hfun I φ).mpr (hS φ hφ)
    · rintro _ ⟨Δ, hΔ, rfl⟩; exact (groundFD_models_iff D hfun Δ (hWF Δ hΔ) I).mp (hD Δ hΔ)
  · rintro ⟨hS, hD⟩
    refine ⟨?_, ?_⟩
    · intro φ hφ; exact (groundSentence_eval hfun I φ).mp (hS _ ⟨φ, hφ, rfl⟩)
    · intro Δ hΔ; exact (groundFD_models_iff D hfun Δ (hWF Δ hΔ) I).mpr (hD _ ⟨Δ, hΔ, rfl⟩)

/-- Finite satisfiability equivalence corollary of Proposition 4.2: a function-free FO(FD) theory
`T` is satisfiable on finite domain `D` iff its grounding `groundTheory D hfun T` is satisfiable. -/
theorem satisfiableOn_iff_ground_satisfiable {L : Language.{0, 0}} (D : Type)
    [Fintype D] [DecidableEq D] (hfun : ∀ n, IsEmpty (L.Functions n))
    (T : FOFDTheory L) (hWF : ∀ Δ ∈ T.defs, Δ.WellFormed) :
    T.SatisfiableOn D ↔ (groundTheory D hfun T).Satisfiable := by
  rw [FOFDTheory.satisfiableOn_iff, PCFDTheory.satisfiable_iff]
  constructor
  · rintro ⟨I, hI⟩
    exact ⟨toGroundVal I, (models_iff_ground D hfun T hWF I).mp hI⟩
  · rintro ⟨v, hv⟩
    refine ⟨ofGroundVal hfun v, (models_iff_ground D hfun T hWF (ofGroundVal hfun v)).mpr ?_⟩
    rw [toGroundVal_ofGroundVal]
    exact hv

end Papers.arxiv_1007_3819
